"""Retrieve the exact external theorem inventory; no upstream proofs are executed."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
REV = "c680a76783d26778c910823416cc40a48df7518d"
BASE = f"https://raw.githubusercontent.com/teorth/equational_theories/{REV}/"
INPUTS = {
    "equations.txt": ("data/equations.txt", "e30e1a6735011ff36fdb228d37b232eb7cda9d4a836cbbefc69c07e6871c8010"),
    "subgraph.lean": ("equational_theories/Subgraph.lean", "63fd9ade107c888ca9b04d57f0a1ee8f0b0fb324fb4646cdac7404f8741301cd"),
}
for name, (path, expected) in INPUTS.items():
    dest = Path(name)
    data = dest.read_bytes() if dest.exists() else urlopen(BASE + path, timeout=30).read()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Source digest mismatch: {name}")
    dest.write_bytes(data)
    print(name, expected)
