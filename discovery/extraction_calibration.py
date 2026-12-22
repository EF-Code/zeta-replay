"""Offline extraction calibration; candidate eligibility is not proof validity.

Only whitespace-prefixed whole-line comments in a fenced tactic body may be
masked. Quote-like Lean syntax, block comments and inline comments retain the
old fail-closed behavior. Signature checks and independent verification stay
unchanged. This is a conservative lexical experiment, not a Lean parser.
"""
from __future__ import annotations
import argparse
import gzip
import json
import re
from pathlib import Path
from discovery import frontier_proof as fp

def mask_whole_line_comments(body: str) -> str:
    # No strings, quoted identifiers, syntax quotations or block-comments:
    # do not assume where a comment starts in those lexical contexts.
    if any(x in body for x in ('"', '«', '»', '`', '/-', '-/')):
        return body
    return re.sub(r'(?m)^[ \t]*--[^\r\n]*', '', body)

def normalized_candidate(raw: str, row: dict):
    # Apply normalization only after finding the exact signature, never to
    # theorem statements or unrelated fenced content.
    for block in reversed(fp.FENCE.findall(raw)):
        m = re.search(r'(?m)^theorem\s+zr_textbook_test\b', block)
        if not m:
            continue
        tail = block[m.start():]
        sep = re.search(r':=\s*by\b', tail)
        if not sep or fp.normalize(tail[:sep.start()]) != fp.normalize(fp.signature(row)):
            continue
        body = tail[sep.end():]
        # Masking is not an accept decision: reuse the old extraction policy.
        candidate = fp.extract('```lean4\n' + tail[:sep.end()]
                               + mask_whole_line_comments(body) + '```', row)
        if candidate is not None:
            return candidate
    return None

def assess(raw: str, row: dict) -> dict:
    old = fp.extract(raw, row)
    new = normalized_candidate(raw, row)
    return {
        'case': row['case'], 'fenced_blocks': len(fp.FENCE.findall(raw)),
        'old_eligible': old is not None, 'new_eligible': new is not None,
        'changed': old != new, 'verified': False,
        'verification_state': 'not_run',
    }

def controls():
    row = {'case': 'control', 'statement': '(n : Nat) : n = n'}
    def raw(body, statement=None):
        return '```lean4\n' + fp.signature(row if statement is None else {**row, 'statement': statement}) + ' := by\n' + body + '\n```'
    cases = {
        'plain': (raw('  rfl'), True),
        'comments': (raw('  -- explain rfl\n  rfl'), True),
        'admission': (raw('  -- explanation\n  sorry'), False),
        'altered_statement': (raw('  rfl', '(n : Nat) : n + 0 = n'), False),
        'inline_comment': (raw('  rfl -- ambiguous'), False),
        'string': (raw('  -- explanation\n  exact "x"'), False),
        'block_comment': (raw('  /- comment -/\n  rfl'), False),
        'command': (raw('  -- comment\n  run_tac do pure ()'), False),
        'empty': (raw('  -- only comment'), False),
    }
    result={}
    for name,(out,expected) in cases.items():
        got=normalized_candidate(out,row) is not None
        assert got == expected, (name, got, expected)
        result[name] = got
    return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    args=parser.parse_args()
    root=args.root/'experiments/frontier-proofs'
    rows={r['case']:r for r in json.loads(gzip.decompress((root/'cohort.json.gz').read_bytes()))}
    result={'scope':'static extraction only; no Lean verifier execution', 'controls':controls(), 'rows':[]}
    for path in sorted((root/'gpu-8b').glob('proofnet-*.json.gz')):
        data=json.loads(gzip.decompress(path.read_bytes()))
        result['rows'].append(assess(data['raw'],rows[data['case']]))
    print(json.dumps(result, indent=2))

if __name__=='__main__':
    main()
