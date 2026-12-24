"""Checks of the exterior curriculum and its measurement receipts.

The streaming matcher tests use the same optional pyahocorasick package
as private data preparation. No private source files are needed.
"""
import importlib.util
from itertools import accumulate, combinations, groupby, product
import json
import os
from pathlib import Path
import subprocess
import struct
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))

import athena_checkpoint as checkpoint
import athena_course as course
import athena_curriculum as curriculum
import athena_progress as progress
from athena_screen import Screen, WIDTH
import athena_trace as trace
import logic_panel


class Fixture(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.panel = self.root / "panel.tsv"
        self.panel.write_bytes(b"seen+:0\ta\tb\nbooks:1\tstart here\t" + bytes(range(65,91))*4 + b"\n")

    def test_record_placement(self):
        # Compare every order of two short lists and every arrangement
        # of the long and short places. Count actual pairs of positions.
        exe = Path(__file__).resolve().parent.parent/"build/athena_placement"
        if not exe.is_file():
            subprocess.run(["make","-s","build/athena_placement"],cwd=exe.parent.parent,check=True)

        def paths(a,b):
            for left in combinations(range(len(a)+len(b)),len(a)):
                v,w = iter(a),iter(b)
                yield tuple(next(v) if k in left else next(w) for k in range(len(a)+len(b)))

        def compare(rows,m,forbidden=()):
            length = sum(q+r for _,q,r in rows)
            origin = tuple(range(len(rows)))
            ends = tuple(k*length//m for k in range(1,m+1))
            def score(order,edges):
                place = [i for i,(a,b) in enumerate(zip((0,)+edges,edges)) for _ in range(a,b)]
                total = at = 0
                for k in order:
                    _,q,r = rows[k]
                    total += sum(place[i]==place[j] for i in range(at,at+q)
                                 for j in range(at+q,at+q+r))
                    at += q+r
                return total
            data = [m,len(rows),len(forbidden)]
            for row in (*rows,*forbidden):
                data.extend(row)
            tape = " ".join(map(str,data)).encode()
            def run(*args):
                return tuple(map(int,subprocess.check_output([exe,*args],input=tape).split()))
            def merit(order):
                return score(order,ends),-sum(i>j for i,j in combinations(order,2))
            choices = list(paths(*([i for i in origin if rows[i][0]==k] for k in (0,1))))
            valid = [x for x in choices if not set(zip(x,x[1:])).intersection(forbidden)]
            if valid:
                order = run()
                self.assertIn(order,valid)
                self.assertEqual(merit(order),max(map(merit,valid)))
            else:
                self.assertNotEqual(subprocess.run([exe],input=tape,capture_output=True).returncode,0)
            if forbidden:
                for option in ("--cuts","--ascent"):
                    self.assertNotEqual(subprocess.run([exe,option],input=tape,capture_output=True).returncode,0)
                return
            # Visit exactly the orders reachable without losing a pair,
            # including detours and exchanges that preserve the score.
            gains = {p:merit(p) for p in valid}
            todo,seen = [origin],{origin}
            while todo:
                p = todo.pop()
                for i in range(len(p)-1):
                    q = p[:i]+(p[i+1],p[i])+p[i+2:]
                    if q in gains and q not in seen and gains[q][0]>=gains[p][0]:
                        seen.add(q)
                        todo.append(q)
            climb = run("--ascent")
            self.assertIn(climb,seen)
            self.assertEqual(gains[climb],max(gains[p] for p in seen))
            short,n = divmod(length,m)
            choices = [tuple(accumulate(x)) for x in paths([short]*(m-n),[short+1]*n)]
            def cuts(v):
                return score(origin,v),-sum(abs(i-j) for i,j in zip(v,ends,strict=True))
            actual = run("--cuts")
            self.assertIn(actual,choices)
            self.assertEqual(cuts(actual),max(map(cuts,choices)))

        for bits in product((0,1),repeat=4):
            v = [(b,i%3+1,(2*i+b)%4+1) for i,b in enumerate(bits)]
            for m in (1,2,3,4,5,7):
                compare(v,m)
            compare(v,3,[(0,1),(2,3)])
        compare([(1,1,1)],2)
        compare([(1,1,4),(1,3,2),(0,2,4),(0,1,1)],4,[(0,1),(2,3),(2,0),(0,2)])
        for data in (b"0 1 0 0 1 1",b"1 1 0 0 0 1",b"1 1 0 2 1 1",b"1 1 0 0 2",
                     b"1 1 0 0 1 2 extra",b"3 1 0 0 1 1",b"1 1 1 0 1 1 0 9",
                     b"1 1 0 1 18446744073709551615 1"):
            self.assertNotEqual(subprocess.run([exe],input=data,capture_output=True).returncode,0)

    def test_dispatch_only_retries_prelaunch_contention(self):
        dest = self.root/"a course"
        (dest/"jobs").mkdir(parents=True)
        real = subprocess.run
        attempts = []
        def start(cmd):
            name,job = cmd[3:5]
            self.assertNotIn(name,attempts)
            attempts.append(name)
            n = len(attempts)
            if n == 1: # no CPU reservation, no worker or receipt
                return subprocess.CompletedProcess(cmd,os.EX_TEMPFAIL)
            if n == 2:
                # Run just the actual generated locking commands. Continued
                # execution could never reach a learner in this fixture.
                script = job.read_text().rsplit("\nexec ",1)[0]+"\nexit 2\n"
                with (self.root/"host.lock").open("a") as host:
                    course.fcntl.flock(host,course.fcntl.LOCK_EX)
                    result = real(["bash","-c",script])
                self.assertEqual(result.returncode,os.EX_TEMPFAIL)
                self.assertTrue(job.with_suffix(".busy").is_file())
            code = 0 if n == 3 else os.EX_TEMPFAIL
            (registry/(name+".exit")).write_text(f"{code} done\n")
            return subprocess.CompletedProcess(cmd,0)
        registry = self.root/"registry"
        registry.mkdir()
        with patch.object(course.runs,"REG",registry),patch.object(course.subprocess,"run",start),patch.object(course.time,"sleep") as wait:
            def read():
                course.dispatch(registry,dest,"recurrent",self.panel,"hear",1)
            read()
            self.assertEqual((len(attempts),wait.call_count),(3,2))
            with self.assertRaises(RuntimeError):
                read() # 75 after starting the worker is a real failure
            self.assertEqual(len(attempts),4)
        with patch.object(course.subprocess,"run",return_value=subprocess.CompletedProcess([],1)):
            with self.assertRaises(subprocess.CalledProcessError):
                read()

    def test_part_sums_and_limits(self):
        sizes = curriculum.parts()
        self.assertEqual(len(sizes),33)
        self.assertEqual(tuple(sum(sizes[:n]) for n in (1,3,9,33)),curriculum.STAGES)
        self.assertTrue(all(0<n<=128*curriculum.MIB for n in sizes))

    def test_pairwise_free_replies(self):
        panel = {"a":(b"dune",b"oak dune"),"x":(b"sea",b"oak dune"),
                 "b":(b"sea",b"elm sea"),"y":(b"dune",b"elm sea")}
        rows = [("a","x","0","8"),("b","y","0","7")]
        read = lambda a,b: progress.correspondence(panel,{"a":a,"b":b},rows)[1:4]
        self.assertEqual(read(b"oak      ",b"elm    "),[1,0,0])
        self.assertEqual(read(b"elm      ",b"oak    "),[0,0,1])
        self.assertEqual(read(b"dune     ",b"sea    "),[0,1,0])
        self.assertEqual(read(b"       oak",b"       elm"),[0,1,0])
        self.assertEqual(progress.words("Straße!".encode()),{"strasse"})
        self.assertEqual(progress.words(b"\xff"+"café car".encode(),1,6),{"café"})
        self.assertFalse(progress.words(b"\xff"+"café car".encode(),2,8))
        with self.assertRaises(ValueError):
            read(b"",b"")
        with self.assertRaises(ValueError):
            progress.correspondence(panel,{"a":b"oak     "},rows[:1]*2)

    def test_parse_is_not_execution(self):
        self.assertEqual(progress.fenced(b"```python\nraise Exception('test')\n```"),(1,1,1,0))
        self.assertEqual(progress.fenced(b"```python\ndef add(x): return x\n```"),(1,1,1,1))
        self.assertEqual(progress.fenced(b"```python\ndef f(:\n```"),(1,1,0,0))
        self.assertEqual(progress.fenced(b"```python\npass"),(1,0,0,0))

    def test_coherence_reads_runs_of_python_and_pairs_of_dialogue(self):
        # The first line continues the prompt's; bare names alone are not code; a dedented run counts whole.
        self.assertEqual(progress.python_lines(b"x)\n    y = 1\n    if y:\n        y += 2\nthe word)\nreceiver\n"),(3,5))
        self.assertEqual(progress.python_lines(b"raise SystemExit(1)\n"),(0,0))
        panel = {"dialogue:0":(b"tea please",b"green tea"),"dialogue:1":(b"a map",b"north road")}
        self.assertEqual(progress.pairing(panel,{"dialogue:0":b"green leaf","dialogue:1":b"north tea"}),(2,2,0))
        self.assertEqual(progress.pairing(panel,{"dialogue:0":b"tea leaf","dialogue:1":b"north tea"}),(2,1,1))
        self.assertEqual(progress.pairing(panel,{"dialogue:0":b"north road","dialogue:1":b"green"}),(2,0,0))

    def test_tinygsm_and_wikidata_hygiene(self):
        q = "Mark has 10 crayons. He gives 2 away. How many are left?"
        code = (
            'def simple_math_problem() -> int:\n'
            '    """\n    Mark has 10 crayons. He gives 2 away. How many are left?\n    """\n'
            '    total = 10\n    given = 2\n    result = total - given\n\n    return result\n'
        )
        out = curriculum.tinygsm_turn(q, code)
        self.assertNotIn(b"simple_math_problem", out)
        self.assertEqual(out.count(b"Mark has 10 crayons"), 1)
        self.assertIn(b"\ntotal = 10\ngiven = 2\nresult = total - given", out)
        wiki = (
            "Ada Lovelace was an English mathematician.\n"
            "Аха страница значений в проекте Викимедиа\n"
            "Entity Google Knowledge Graph identifier /g/11j4jv25k2\n"
            "Riikka Sarasoja-Lilja Sports-Reference.com ID sa/riikka-1\n"
        ).encode()
        cleaned = curriculum.clean(wiki, "wikidata")
        self.assertEqual(cleaned, b"Ada Lovelace was an English mathematician.")

    def test_tinygsm_only_removes_the_final_grader_echo(self):
        start = 'def simple_math_problem() -> int:\n    result = total - spent\n'
        end = '\n    return result\n'
        echo = "print(f'<<<{result}>>>')"
        for marker in (echo, echo.replace("'", '"') + '\n    # ',
                       echo + " # result for grading\n    print('')\n    # End",
                       "print(f'<<<{math.ceil(result)}>>>')",
                       "print(f'<<<{result}%>>>')"):
            self.assertEqual(curriculum.tinygsm_turn('Q', start + '    ' + marker + end),
                             b'Q\nresult = total - spent')
        for body in ('print(result)', echo + '\n    result += 1', echo + '\n    print(value)'):
            out = curriculum.tinygsm_turn('Q', start + '    ' + body + end)
            self.assertIn(body.splitlines()[-1].strip().encode(), out)
            self.assertNotIn(b'<<<', out)
        out_mid = curriculum.tinygsm_turn('Q', start + '    ' + echo + '\n    # intermediate\n    result += 1' + end)
        self.assertIn(b'result += 1', out_mid)
        self.assertNotIn(b'<<<', out_mid)
        self.assertEqual(curriculum.tinygsm_turn('Q', start + '    ' + echo), b'Q\nresult = total - spent')
        self.assertIn(echo.encode(), curriculum.tinygsm_turn('Q', 'result = 3\n' + echo + '\nreturn result'))

    def test_python_codes_keeps_opening_out_of_request(self):
        row = dict(instruction=' Choose a value ', input='Here is one.', output='v = 5',
                   text='a field with both voices')
        self.assertEqual(curriculum.python_codes_turn(row),
                         (b'Choose a value',b'Here is one.\nv = 5'))
        self.assertEqual(curriculum.python_codes_turn(dict(row,input='  ')),
                         (b'Choose a value',b'v = 5'))
        for change in [dict(instruction=''),dict(input=None),dict(output='')]:
            with self.assertRaises(ValueError):
                curriculum.python_codes_turn(dict(row,**change))

    def test_donors_preserve_byte_positions_and_minimize_fixed_requests(self):
        q = [b'aa', b'aa', b'aa', 'é'.encode(), b'qq', b'z', b'y', b'bb']
        turns = [(int(j==7),s,bytes([j+1])*(j+1)) for j,s in enumerate(q)]
        order = curriculum.exchange_requests(turns)
        self.assertEqual(sorted(order),list(range(len(turns))))
        self.assertEqual(sum(q[i]==q[j] for i,j in enumerate(order)),2)
        self.assertEqual(order[7],7)
        at = out = 0
        for (pool,question,answer),j in zip(turns,order):
            self.assertEqual(pool,turns[j][0])
            self.assertEqual(at+len(question),out+len(q[j]))
            at += len(question)+len(answer)
            out += len(q[j])+len(answer)
        self.assertEqual(curriculum.exchange_requests([]),[])
        with self.assertRaises(ValueError):
            curriculum.exchange_requests([(0,'é',b'answer')])

    def test_prompt_exchange_keeps_response_positions(self):
        w = 1 << 32
        (self.root/"ask.tsv").write_bytes(b"code:a\tone\tother\tA\\n\ncode:b\ttwo\twrite\tA\\n\n")
        log = self.root/"ask.err"
        log.write_text(f"gauge choices=code:a 0/0 {w}/{w}\ngauge choices=code:b {w}/{w} {w}/0\n")
        real = progress.writing(self.root)
        log.write_text(f"gauge choices=code:a {w}/{w} {w}/0\ngauge choices=code:b 0/0 {w}/0\n")
        swap = progress.writing(self.root)
        test = ["late","code:a","code:b","1","2"]
        _, flow, arc = list(progress.contrast(real,swap,[test]))
        self.assertEqual(flow[-4:],[0,0,1,0])
        self.assertEqual(arc[-3:],[1,0,0])
        self.assertGreater(arc[-4],0)
        for batch in [[],[test,test],[test[:2]+["code:a","1","2"]],[test[:3]+["0","3"]]]:
            with self.assertRaises(ValueError):
                list(progress.contrast(real,swap,batch))
        swap[0]["code:b"] = (b"two",b"A!")
        with self.assertRaises(ValueError):
            list(progress.contrast(real,swap,[test]))
        log.write_text(f"gauge choices=code:a {w}/0\n")
        with self.assertRaises(ValueError):
            progress.writing(self.root)

    def test_closed_comparisons(self):
        # The incoming price is solely a row and a column effect.
        # Only the issued price includes a cost of changing donors.
        panel,counts,control = {},{},{}
        scale = 1<<progress.reads.FRACTION
        for i in range(3):
            for j in range(3):
                k = f"{i}{j}"
                panel[k] = bytes([65+j,97+i]),bytes([49+i])
                price = (3*i+j)*scale
                counts[k] = [(price,price+(i!=j)*scale)]
                control[k] = [(price//2,price//2)]
        rows = [["all","00","01","02","1","0","1"],
                ["all","11","12","10","1","0","1"],
                ["all","22","20","21","1","0","1"]]
        def read(batch):
            return list(progress.cycles((panel,counts),(panel,control),batch))
        _,flow,arc = read(rows)
        self.assertEqual(flow[4:],[0]*7+[0,3,0])
        self.assertEqual(arc[4:],[1000000,0]+[1000000]*5+[3,0,0])
        self.assertEqual(read(rows),read(list(reversed(rows))))
        for batch in ([],iter(()),rows[1:],rows+[rows[0]],[["all"]]):
            with self.assertRaises(ValueError):
                read(batch)
        for idx,bad in ((0,""),(1,"11"),(2,"00"),(2,"02"),(3,"00"),(4,"0"),(4,"-1"),(6,"2")):
            changed = [list(r) for r in rows]
            changed[0][idx] = bad
            with self.assertRaises(ValueError):
                read(changed)
        with self.assertRaises(ValueError):
            read([r[:4]+["0"]+r[5:] for r in rows])
        del counts["02"]
        with self.assertRaises(ValueError):
            read(rows)

    def test_splice_matches_direct_assignment(self):
        p = {0:1,1:2,2:0,3:4,4:3}
        n = {k:1+(k>2) for k in p}
        def cost(i,j):
            return (i-j)**3+j**2+2*i
        one = {k:cost(k,v)-cost(k,k) for k,v in p.items()}
        two = {k:cost(k,p[v])-cost(k,k) for k,v in p.items()}
        totals = list(progress.close_prices(p,n,one,two))
        self.assertEqual(totals[0],(sum(one.values()),sum(n.values())))
        for drop,actual in zip(p.values(),totals[1:],strict=True):
            q = {k:(p[drop] if v==drop else v) for k,v in p.items() if k!=drop}
            self.assertEqual(set(q),set(q.values()))
            self.assertEqual(actual,(sum(cost(k,v)-cost(k,k) for k,v in q.items()),sum(n[k] for k in q)))

    def test_repeated_prompt_is_blind_to_future(self):
        (self.root/"ask.tsv").write_bytes(b"code:a\tq\tX\tAB\ncode:b\tq\tXY\tACD\n")
        log = self.root/"ask.err"
        prefix = "gauge choices=code:a 3/1 4/1\ngauge choices=code:b 3/1 2/2 1/5\n"
        raw = "gauge octets=code:a 58\ngauge octets=code:b 5859\n"
        log.write_text(prefix+raw)
        progress.writing(self.root)
        for s in [raw.replace("5859","5958"), raw.splitlines(True)[0], raw+raw]:
            log.write_text(prefix+s)
            with self.assertRaises(ValueError):
                progress.writing(self.root)
        log.write_text(prefix.replace("b 3/1","b 3/2")+raw)
        with self.assertRaises(ValueError):
            progress.writing(self.root)

    def test_repeats_keep_raw_octets_and_both_halves(self):
        (self.root/"ask.tsv").write_bytes(b"code:a\tq\tX\tA\ncode:b\tp\tY\tB\n")
        log = self.root/"ask.err"
        unit = bytes(range(24))
        def write(x):
            log.write_text(f"gauge octets=code:a {x.hex()}\ngauge octets=code:b {(b' '*49).hex()}\n")
        write(unit*2+b" "*8+unit[:23]*2)
        rows = list(progress.repeats([self.root]))
        self.assertEqual(rows[1][1:],[2,151,57,49,2,1,96,48])
        def reports():
            yield self.root
            write(unit)
            yield self.root
        with self.assertRaises(ValueError):
            list(progress.repeats(reports()))

    def test_source_continuity_counts_blind_thirds(self):
        source = self.root/"first.bin"
        source.write_bytes(b"aaaaaabbbbbb")
        source.with_suffix(".tsv").write_text("offset\tlength\tsource\n0\t6\tbooks\n6\t6\twikidata\n")
        (self.root/"ask.tsv").write_bytes(b"books:0\tq\tx\taaaaaaaaa\nwiki:0\tp\ty\tbbbbbbbbb\n")
        log = self.root/"ask.err"
        def write(a,b):
            log.write_text(f"gauge octets=books:0 {a.hex()}\ngauge octets=wiki:0 {b.hex()}\n")
        write(b"aaabbbbbbaaa", b"bbbcccbbb")
        rows = list(progress.continuity(source,[self.root]))
        ref, own = [r[2:] for r in rows if r[1]=="all"]
        self.assertEqual(ref,[2,2,2,2,2,2,4])
        self.assertEqual(own,[2,2,0,1,0,0,1])
        write(b"aaa",b"bbbcccbbb")
        with self.assertRaises(ValueError):
            list(progress.continuity(source,[self.root]))
        with self.assertRaises(ValueError):
            progress.source_reader([("books",b"aa"),("books",b"a"),("code",b"bbb")])

    def test_source_windows_follow_real_joins(self):
        runs = [(1,b"xy"),(1,b"zaa"),(2,b"xxxyz"),(4,b"aazyx"),(1,b"azy")]
        values = [b"xyz",b"zaaxx",b"aazyx",b"xyzy",b"",b"xyz"*8,b"Xzyx"]
        self.check_marks(values,runs,3)
        # A five-letter match crosses a change of source.
        lengths,tags = trace.mark(values,runs,3)[1]
        self.assertEqual(lengths[-1],5)
        self.assertEqual(tags,[0,0,1,0,0])
        self.assertEqual(list(trace.origins(b"xyzab",[0,0,1,2,2],3)),[(0,1,1),(1,2,3),(3,2,2)])
        self.assertEqual(list(trace.origins(b"   \x00x",[0,0,1,2,2],3)),[])

    def test_source_masks_and_order(self):
        letters = bytes(range(256))
        values = [letters,letters[::-1],b"abaababbaabaa",b"aaaba",b"x",b""]
        runs = [(1 << 63,letters[::2]),(8,letters[1::2]),(4,b"abaababba"),
                (4,b"aba"),(2,b"aababab"),(1,letters[27:73])]
        for width in (1,2,3,32,256):
            self.check_marks(values,runs,width)

    def check_marks(self,values,runs,width):
        stream = b"".join(x for _,x in runs)
        by = {}
        for tag,parts in groupby(runs,key=lambda p:p[0]):
            data = b"".join(piece for _,piece in parts)
            for i in range(width,len(data)+1):
                w = data[i-width:i]
                by[w] = by.get(w,0) | tag
        expected = []
        for value in values:
            sizes = []
            masks = []
            for i in range(1,len(value)+1):
                size = 0
                while size<i and value[i-size-1:i] in stream:
                    size += 1
                sizes.append(size)
                masks.append(by.get(value[i-width:i],0) if i>=width else 0)
            expected.append((sizes,masks))
        for reader in [trace.direct]+([trace.native] if trace.HELPER.is_file() else []):
            self.assertEqual(trace.mark(values,runs,width,reader),expected)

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

    def test_arc_loss_is_distinct_from_absent_flow(self):
        w = 1 << 32
        self.assertEqual(checkpoint.writing_cost(0),32<<checkpoint.reads.FRACTION)
        self.assertLess(checkpoint.writing_cost(w),checkpoint.writing_cost(1))
        with self.assertRaises(ValueError):
            checkpoint.writing_cost(w+1)
        rows = [("world:0",b"q",b"abc")]
        with self.assertRaises(ValueError):
            checkpoint.writing_receipt(self.root,rows,{"world:0":[(0,0)]})
        checkpoint.writing_receipt(self.root,rows,{"world:0":[(0,0),(1,0),(w,w)]})
        got = (self.root/"selection.tsv").read_text().splitlines()[1].split()
        self.assertEqual(got[:5],["world:0","3","1","2","1"])

    def test_match_the_same_positions_across_reports(self):
        root = self.root
        (root/"ask.tsv").write_text("books:1\tQ\tabc\tabc\n")
        (root/"full.tsv").write_text("row\tside\tbytes\ttext_overlap\nbooks:1\treference\t3\t1\n")
        origin = "row\tside\toffset\tlength\tsources\nbooks:1\treference\t{}\t1\tbooks\n"
        def record(index,flow):
            (root/"ask.err").write_text(f"gauge flows=books:1 0 0 {flow}\n")
            (root/"origins.tsv").write_text(origin.format(index))
            return progress.measured(root)
        a,b = record(0,1<<30),record(1,1<<31)
        rows = list(progress.matched([a,b]))
        self.assertIn(["unmarked-mb","all",1,1,2000,1000,1,0],rows)
        self.assertIn(["whole-mb","books",0,0,"-","-",0,0],rows)
        self.assertEqual(progress.hearing_price(0),33<<progress.reads.FRACTION)
        with self.assertRaises(ValueError):
            record(3,1)
        with self.assertRaises(ValueError):
            record(0,1<<33)
        (root/"ask.tsv").write_text("books:1\tchanged\tabc\tabc\n")
        with self.assertRaises(ValueError):
            list(progress.matched([a,record(1,1)]))

    def test_ledger_is_inside_the_state(self):
        line = b"lesson\t7\tabc\t0\t0\t7\t3\n"
        state = checkpoint.FORMAT + struct.pack("@12N",*([0]*11),len(line)) + line
        (self.root/"state").write_bytes(state)
        (self.root/"heard.tsv").write_bytes(checkpoint.HEADER + line)
        self.assertEqual(checkpoint.history(self.root)[0]["moments"],"3")
        (self.root/"state").write_bytes(state.replace(checkpoint.FORMAT,checkpoint.PREVIOUS))
        self.assertEqual(checkpoint.history(self.root)[0]["moments"],"3")
        for data in [b"",state[:-1],state.replace(b"abc",b"xyz"),state.replace(checkpoint.FORMAT,b"athena-state-5\0")]:
            (self.root/"state").write_bytes(data)
            with self.assertRaises(ValueError):
                checkpoint.history(self.root)

    def test_course_only_shares_the_first_lesson(self):
        self.assertEqual(course.STOPS,[0,2,8,16,32])
        run = self.root/"instance"
        live = run/"live"
        live.mkdir(parents=True)
        (live/"state").touch()
        for arm in ("recurrent","retention"):
            (self.root/arm).mkdir()
            for i,block in enumerate([b"first",arm.encode()[:4]]):
                p = self.root/arm/f"{i:02d}.bin"
                p.write_bytes(block)
                p.with_suffix(".json").write_text(json.dumps(dict(
                    part=i,bytes=len(block),sha256=curriculum.digest(p),panel=curriculum.digest(self.panel))))

        def record(i):
            p = self.root/"recurrent"/f"{i:02d}.bin"
            size = str(p.stat().st_size)
            return dict(file=str(p),sha256=curriculum.digest(p),segment="0",octets=size,to=size,**{"from":"0"})

        with patch.object(course,"SIZE",[5,4]), patch.object(course,"history",return_value=[record(0)]) as h:
            self.assertEqual(course.position(self.root,run,"retention"),1)
            h.return_value.append(record(1))
            self.assertEqual(course.position(self.root,run,"recurrent"),2)
            with self.assertRaises(ValueError):
                course.position(self.root,run,"retention")
            h.return_value[-1]["to"] = "3"
            with self.assertRaises(ValueError):
                course.position(self.root,run,"recurrent")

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
