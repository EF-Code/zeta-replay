import json
import unittest

from scripts.train_colab import SOURCE_REPO, SOURCE_REV, encode, select_train_rows


class ToyTokenizer:
    eos_token_id = 0

    def encode(self, text, add_special_tokens=False):
        return list(text.encode())


def example(split="train", src=SOURCE_REPO, goal="⊢ True"):
    return {"split": split, "source": {"repository": src, "commit": SOURCE_REV},
            "goal_before": goal, "tactic": "trivial"}


class TrainingInputs(unittest.TestCase):
    def test_fixture_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "fixture"):
            select_train_rows(json.dumps(example(src="local-test")).encode())

    def test_held_out_row_not_trained(self):
        raw = "\n".join(map(json.dumps, [example(), example("test", goal="⊢ True ∧ True")]))
        self.assertEqual(select_train_rows(raw.encode()), [example()])

    def test_cross_split_duplicate_rejected(self):
        raw = "\n".join(map(json.dumps, [example(), example("test")]))
        with self.assertRaisesRegex(ValueError, "identical"):
            select_train_rows(raw.encode())

    def test_labels_mask_prompt_and_padding_not_used(self):
        row = encode(example(), ToyTokenizer(), 1000)
        response = [*b"trivial", 0]
        n = len(row["labels"]) - len(response)
        self.assertEqual(row["labels"], [-100] * n + response)
        self.assertEqual(row["input_ids"][-len(response):], response)
        self.assertIsNone(encode(example(), ToyTokenizer(), 10))
