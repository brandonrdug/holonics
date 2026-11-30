#!/usr/bin/env -S python3 -I
"""sentence_score.py NAME=DIR [NAME=DIR ...]: a ruler for the sentence world's held panel (`athena host complete-language
write-sentence-panel`, written by `write-next`; the world is `crates/athena/src/sentences.rs`, whose lexicon this mirrors).

For each kind it counts the writes that begin with the whole reference answer and close it with a line feed (`whole`), and those whose
first word is the reference's. For the kinds where a verb agrees with a head across what stands between (`agree`, `tense`), it parts the
records into cells by span (the words between the head noun and the verb's place) and by an attractor (a noun of the other number between
them), and counts the whole writes and the misses in each cell, with the misses' number: a miss written in the head's number or the
other's (the formal thread's G-Z95: a leak's misses grow with span and fall symmetrically; a lock's sit at attractors, flat in span,
leaning to the marked number). `nest` is parted by depth. Outside the machine; the records are generated, so nothing here derives from
private text.
"""
import collections
import sys

NOUNS = [('dog', 'dogs'), ('cat', 'cats'), ('bird', 'birds'), ('child', 'children'), ('man', 'men'), ('woman', 'women'), ('mouse', 'mice'),
         ('fox', 'foxes'), ('wolf', 'wolves'), ('horse', 'horses'), ('goose', 'geese'), ('baby', 'babies')]
SINGULAR = {s: i for i, (s, _) in enumerate(NOUNS)}
PLURAL = {p: i for i, (_, p) in enumerate(NOUNS)}
INTRANSITIVE = [('runs', 'run', 'ran'), ('sings', 'sing', 'sang'), ('sleeps', 'sleep', 'slept'), ('jumps', 'jump', 'jumped'),
                ('swims', 'swim', 'swam'), ('waits', 'wait', 'waited')]
FORM_NUMBER = {}
for sg, pl, _ in INTRANSITIVE:
    FORM_NUMBER[sg], FORM_NUMBER[pl] = 'sg', 'pl'
TIMES = {'today', 'now', 'yesterday', 'before'}


def number(word):
    return 'sg' if word in SINGULAR else 'pl' if word in PLURAL else None


def cell(expression):
    """(span, attractor, head number) for an agreement record."""
    words = expression.split()
    if words and words[0] in TIMES:
        words = words[1:]
    nouns = [(i, number(w)) for i, w in enumerate(words) if number(w)]
    head_at, head = nouns[0]
    span = len(words) - head_at - 1
    attractor = any(n != head for _, n in nouns[1:])
    return span, attractor, head


def main():
    for arg in sys.argv[1:]:
        name, d = arg.split('=', 1)
        by = collections.defaultdict(lambda: [0, 0, 0])
        cells = collections.defaultdict(lambda: [0, 0, 0, 0])
        depth = collections.defaultdict(lambda: [0, 0])
        for line in open(f'{d}/forms.written', encoding='utf-8', errors='replace', newline='\n'):
            f = line.rstrip('\n').split('\t')
            if len(f) < 4:
                continue
            kind = f[0].split(':')[1]
            known, w, r = f[1], f[2], f[3]
            expression = known.split('\\n')[-1].rsplit(' = ', 1)[0]
            whole = w.startswith(r) and (w[len(r):].startswith('\\n') or len(w) == len(r))
            b = by[kind]
            b[0] += 1
            b[1] += int(whole)
            b[2] += int(w.split('\\n')[0].split(' ')[:1] == r.split(' ')[:1])
            if kind in ('agree', 'tense'):
                span, attractor, head = cell(expression)
                c = cells[(kind, min(span, 6), attractor)]
                c[0] += 1
                c[1] += int(whole)
                if not whole:
                    written = w.split('\\n')[0].split(' ')[0].rstrip('.')
                    n = FORM_NUMBER.get(written)
                    c[2] += int(n == head)
                    c[3] += int(n is not None and n != head)
            if kind == 'nest':
                k = expression.count(' that ')
                depth[k][0] += 1
                depth[k][1] += int(whole)
        total = sum(b[1] for b in by.values())
        print(f'SENTENCE_SCORE {name} whole {total}/{sum(b[0] for b in by.values())} | ' + ' '.join(f'{k} {v[1]}/{v[0]} (first word {v[2]})' for k, v in sorted(by.items())))
        for (kind, span, attractor), c in sorted(cells.items()):
            print(f'SENTENCE_CELL {name} {kind} span={span} attractor={"yes" if attractor else "no"} records={c[0]} whole={c[1]} misses_head_number={c[2]} misses_other_number={c[3]}')
        for k, (n, whole) in sorted(depth.items()):
            print(f'SENTENCE_NEST {name} depth={k} records={n} whole={whole}')


if __name__ == '__main__':
    main()
