"""Data-free controls for transport. Optional second argument tests a real card, too."""
import contextlib
import io
import itertools
import subprocess
import sys

import numpy as np

import gesture_panel as senses
import return_panel as words


def run(binary, mode, data, *args):
    return subprocess.run([binary, mode, *args], input=data, stdout=subprocess.PIPE, check=True).stdout


def audio():
    assert senses.EDGES.size == senses.BANDS
    x = np.zeros((3, senses.WINDOW), dtype=np.int64)
    x[1, 128] = 1000
    x[2] = np.tile([32767, 0, -32768, 0], 64)
    p = senses.spectrum(x)
    assert not p[0].any() and not senses.sound(p[:1]).any()
    assert np.array_equal(p[1], 1000000*np.diff(np.append(senses.EDGES, 127)))
    assert senses.EDGES[p[2].argmax()] <= 63 < senses.EDGES[p[2].argmax()+1]
    assert np.array_equal(senses.spectrum(x[1:]), p[1:])
    assert np.array_equal(senses.stretch(np.array([[0], [12]]), 3).flatten(), [0, 6, 12])
    assert all(senses.log_bits(1 << i) == i << 16 for i in range(16))


def symbols(binary):
    for varied in (False, True):
        with contextlib.redirect_stdout(io.StringIO()):
            counts = words.test(binary, itertools.chain(words.relations(varied), words.shells()),
                                itertools.chain(words.questions(), words.closures()))
        for group in ("flat", "swap", "interrupted"):
            assert counts[group]["right"] == 1024 and counts[group]["pooled"] == 512
        assert counts["gap"]["right"] == (1024 if varied else 512)
        assert counts["interrupted"]["unreduced"] == 256
        assert counts["after-close"]["right"] == 756 and counts["returned"]["silent"] == 12
    # Opening a second pair, then crossing, leaves it open. A previously paired
    # column separates on the first contradictory stretch. Queries cannot teach.
    stream = b"2 0 1\n2 2 3\n0 4 0 2 1 42\n0 1 0\n0 1 0\n1 0\n0 1 0\n"
    lines = run(binary, "stream", stream, "original").splitlines()
    assert [int(line.split()[3]) for line in lines] == [4, 2, 2, 0]
    assert lines[1] == lines[2]


def panel(binary, card):
    # An odd number of rows, non-power-of-two time and a zero path. Identity of each queried
    # example with its training mate makes a held-out label reversal an exact negative control.
    def data(reverse):
        rows = ["9 5"]
        for fold, a in itertools.product((1, 2), range(2)):
            r = [(i*i+(i//5)*a*19+i%7) % 113 for i in range(45)]
            rows.append(" ".join(map(str, [0, fold, a ^ (reverse and fold == 2), *r])))
        rows += ["1 0 0" + " 0"*45, "1 0 1" + " 1"*45, "1 1 1" + " 2"*45]
        return ("\n".join(rows)+"\n").encode()

    for swapped in (False, True):
        raw = data(swapped)
        result = run(binary, "panel", raw, "card=here")
        if card:
            assert run(binary, "panel", raw, "card") == result
        line = next(r for r in result.splitlines() if r.startswith(b"raw+area sound "))
        assert (b"0/4" if swapped else b"4/4") in line, line



def retention(binary):
    import preservation_panel as pp

    with contextlib.redirect_stdout(io.StringIO()):
        arms = pp.dialogue(binary)
        same, distinct, stale, again = pp.collision(binary)
    assert arms['old-shared']['flat']['right'] == 0
    assert arms['one-shared']['flat']['right'] == 512
    for case in ('shared', 'unfamiliar', 'damaged', 'long-damaged'):
        for group in ('flat', 'swap', 'interrupted'):
            assert arms[case][group]['right'] == 1024, (case, group)
        assert arms[case]['after-close']['right'] == 756
    assert arms['old-damaged']['after-close']['right'] == 512
    assert arms['learn']['restore']['right'] == arms['learn']['keep']['right'] == 32
    assert arms['cut']['keep']['right'] == 0
    assert [r[0][3] for r in (same, distinct, stale, again)] == [0, 2, 0, 2]
    assert distinct[2] == stale[2][:30] == again[2][:30]
    for case in (distinct, again):
        assert [row[0] for row in case[1]] == [0, 1]
        assert case[1][0][5:7] == case[1][1][5:7]  # equal global summaries
    assert [row[0] for row in stale[1]] == [0, 0]
    # Unit sphere change, no modality marker. Inspect the released fit
    # against the same read before sealing it, with both directions used.
    shapes = [b' '.join([a]*8) for a in (b'5 0', b'0 5')]
    train = [b'1 '+shapes[0]]*60 + [b'2 '+shapes[1]]*60
    policy, ans, seq = pp.replay(binary, b'8 2 2', train, shapes)
    assert policy[2] > 1 and [r[0] for r in ans] == [0, 1]
    assert policy[7] < policy[6]
    # This comparison is causal even when the current teaching label changes.
    _, _, other = pp.replay(binary, b'8 2 2', train[:-1]+[b'1 '+shapes[1]], shapes)
    assert seq == other
    data = b'ababcde\x00kz'*80
    assert run(binary, "ages", data, "write") == run(binary, "ages", data, "write")


if __name__ == '__main__':
    program = sys.argv[1]
    audio()
    symbols(program)
    retention(program)
    panel(program, "card" in sys.argv[2:])
    passage = bytes(range(256))*4 + b"abacabadabacaba"*100
    output = run(program, "bytes", passage, "write")
    assert output == run(program, "bytes", passage, "write")
    assert len(output.splitlines()) == 8 and output.count(b" writes ") == 4
    print("transport controls passed")
