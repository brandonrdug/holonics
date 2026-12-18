"""Checks of the exterior curriculum and its measurement receipts.

The streaming matcher tests use the same optional pyahocorasick package
as private data preparation. No private source files are needed.
"""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))

import athena_checkpoint as checkpoint
import athena_curriculum as curriculum
from athena_screen import Screen, WIDTH
import logic_panel


class Fixture(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.panel = self.root / "panel.tsv"
        self.panel.write_bytes(b"seen+:0\ta\tb\nbooks:1\tstart here\t" + bytes(range(65,91))*4 + b"\n")

    def test_part_sums_and_limits(self):
        sizes = curriculum.parts()
        self.assertEqual(len(sizes),33)
        self.assertEqual(tuple(sum(sizes[:n]) for n in (1,3,9,33)),curriculum.STAGES)
        self.assertTrue(all(0<n<=128*curriculum.MIB for n in sizes))

    def test_lessons_keep_the_interleaved_sentence_forms(self):
        text = logic_panel.relations(160).encode()
        whole = list(curriculum.relation_rows(text,0))
        arms = [list(curriculum.relation_rows(text,i)) for i in range(1,5)]
        self.assertEqual(len(whole),160)
        self.assertEqual(sum(arms,[]),whole)
        for rows in arms:
            for clue in (b" chased ",b" spoke ",b" north "):
                self.assertEqual(sum(clue in r for r in rows),10)
            self.assertEqual(sum(b" to " in r and not r.startswith(b"The ") for r in rows),10)
        self.assertEqual(list(curriculum.relation_rows(text,5)),arms[0])

    def test_no_false_join_between_documents(self):
        index = self.root / "DOCS_logic.tsv"
        text = self.root / "DOCS_logic.bin"
        index.write_text("document title_octets text_octets opens closes\n"
                         "1 1 2 1 0\n1 0 2 0 1\n2 1 1 1 0\n3 0 2 0 1\n4 2 1 1 1\n")
        text.write_bytes(b"T1234P567TX8")
        self.assertEqual(list(curriculum.groups(self.root,"logic")),[(1,4),(11,1)])
        text.write_bytes(text.read_bytes()[:-1])
        with self.assertRaises(ValueError):
            list(curriculum.groups(self.root,"logic"))

    def test_history_uses_only_message_text(self):
        contents = [{"type":"message","role":k,"content":[{"type":"input_text","text":k}]}
                    for k in ("user","developer","assistant","system")]
        contents.append({"role":"assistant","type":"message","content":[{"type":"image","text":"ignored"}]})
        d = json.dumps({"replacement_history":contents,"window_number":1}).encode()
        self.assertEqual(list(curriculum.messages(d)),[b"user",b"assistant"])

    @unittest.skipUnless(importlib.util.find_spec("ahocorasick"),"optional streaming matcher")
    def test_retention_uses_a_new_screen_after_the_first_hearing(self):
        school = self.root / "school"
        school.write_bytes(b"a lesson\na lesson\n")
        first = Screen(self.panel)
        later = Screen(self.panel,school=school)
        self.assertFalse(first.rejects(b"ab"))
        self.assertTrue(later.rejects(b"ab"))
        self.assertTrue(later.rejects(b"a lesson"))
        self.assertFalse(later.rejects(b"another lesson"))
        first = self.root/"first"
        second = self.root/"second"
        first.write_bytes(b"ab a lesson ab")
        second.write_bytes(b" a lesson ab")
        n = first.stat().st_size
        self.assertFalse(later.scan([first],lesson_end=n))
        self.assertEqual(later.scan([first,second],lesson_end=n)[("lesson","school:0")],(n+1,8))

    def test_partial_panel_fails(self):
        (self.root/"ask.tsv").write_bytes(b"seen+:0\ta\tb\tb\n")
        (self.root/"ask.err").write_bytes(b"")
        with self.assertRaises(ValueError):
            checkpoint.receipts(self.root,self.panel)

    @unittest.skipUnless(importlib.util.find_spec("ahocorasick"),"optional streaming matcher")
    def test_exclusions_across_every_chunk_boundary(self):
        s = Screen(self.panel)
        self.assertFalse(s.rejects(b"ab"))
        text = b"abcstart here" + bytes(range(65,91))*4
        expected = list(s.find([text]))
        self.assertIn(("prompt","books:1",3,10),expected)
        self.assertIn(("answer","books:1",3,114),expected)
        for i in range(len(text)+1):
            self.assertEqual(list(s.find([text[:i],b"",text[i:]])),expected)
        self.assertEqual(list(s.find(text[i:i+1] for i in range(len(text)))),expected)
        for i in range(41):
            self.assertTrue(s.rejects(text[13+i:13+i+64]))

    @unittest.skipUnless(importlib.util.find_spec("ahocorasick"),"optional streaming matcher")
    def test_sensory_interior_is_protected_even_under_another_name(self):
        path = self.root/"shown"
        x = bytes(i%8 for i in range(WIDTH*WIDTH))
        path.write_bytes(b"A"+x+b"A\n")
        s = Screen(self.panel,shown=[path])
        self.assertTrue(s.rejects(b"B"+x+b"B\n"))
        self.assertFalse(s.rejects(x[1:]))
        self.assertIn(("raster","shown:0",1,len(x)),list(s.find([b"B"+x[:1],x[1:]])))


if __name__=="__main__":
    unittest.main()
