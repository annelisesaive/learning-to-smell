"""Reproduce the notebook in a new kernel and cross-check its reported results."""
import base64
from pathlib import Path
import re
import unittest

import nbformat
from nbclient import NotebookClient

ROOT = Path(__file__).resolve().parent


def output_text(book):
    return [out.text for cell in book.cells if cell.cell_type == "code"
            for out in cell.outputs if out.output_type == "stream"]


class Reproduction(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.book = nbformat.read(ROOT / "experiment.ipynb", as_version=4)
        cls.expected = output_text(cls.book)
        for cell in cls.book.cells:
            if cell.cell_type == "code":
                cell.outputs = []
        client = NotebookClient(cls.book, kernel_name="python3", timeout=120)
        client.execute(cwd=str(ROOT))
        cls.actual = output_text(cls.book)
        cls.report = "\n".join(cls.actual)

    def test_all_outputs(self):
        self.assertEqual(self.expected, self.actual)

    def test_selected_design(self):
        self.assertIn("32 of 210", self.report)
        self.assertIn("1 vs 4  2 vs 5  3 vs 6", self.report)
        self.assertIn("1 vs 3  2 vs 4  5 vs 6", self.report)
        self.assertIn("7.4 percentage points", self.report)

    def test_boundary_and_negative_control(self):
        self.assertIn("772583/5924313", self.report)
        self.assertIn("Both groups lose {'reversal': True, 'prefer A for P': False, "
                      "'prefer B for Q': False}", self.report)

    def test_sensitivity_ranks(self):
        self.assertEqual(re.findall(r"rank (\d) of 4", self.report), ["2", "2", "4", "2"])

    def test_offline_downloads_match_sources(self):
        page = (ROOT / "index.html").read_text(encoding="utf-8")
        files = re.findall(r"atob\('([A-Za-z0-9+/=]+)'\)", page)
        names = ["experiment.ipynb", "OdorLearning.lean", "Mechanisms.lean"]
        self.assertEqual(len(files), len(names))
        for name, encoded in zip(names, files):
            self.assertEqual(base64.b64decode(encoded), (ROOT / name).read_bytes(), name)


if __name__ == "__main__":
    unittest.main(verbosity=2)
