"""Score the listener's question-only releases against GSM8K development answers (exterior; the
listener never reads an answer). Release section i of a run over development_release.hlsn is
development row dev_indices[OFFSET + i], where OFFSET is the number of development sections before
the first released one (0 unless the release file was cut). The reference answer is the text after
the solution's last '#### '; the released answer is the text after the release's last '####' up to
its line end, both with whitespace and thousands commas removed. A release without '####' is
counted as no_answer. This reading is answer accuracy and nothing else: it is never a code length.

usage: python3 -I score_release.py LISTENER_LOG TRAIN_JSONL PARTITION_JSON [OFFSET]
"""
import json
import re
import sys


def answer(text):
    if "####" not in text:
        return None
    tail = text.rsplit("####", 1)[1].split("\n", 1)[0]
    return re.sub(r"[\s,]", "", tail)


def main():
    log_path, train_path, partition_path = sys.argv[1:4]
    offset = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    rows = [json.loads(x) for x in open(train_path, "rb").read().splitlines() if x.strip()]
    dev = json.load(open(partition_path))["dev_indices"]
    log = open(log_path, encoding="utf-8").read()
    stops = dict(re.findall(r"^released section=(\d+) .*?stop=(\w+)", log, re.M))
    texts = re.findall(r"^released_text section=(\d+) begin\n(.*?)\nreleased_text section=\1 end$", log, re.M | re.S)
    correct = wrong = missing = 0
    for index, text in texts:
        row = dev[offset + int(index)]
        reference = answer(rows[row]["answer"])
        released = answer(text)
        if released is None:
            missing += 1
            verdict = "no_answer"
        elif released == reference:
            correct += 1
            verdict = "correct"
        else:
            wrong += 1
            verdict = "wrong"
        print(f"release section={index} development_row={row} stop={stops.get(index, 'unknown')} reference={reference} released={released} {verdict}")
    print(f"releases={len(texts)} correct={correct} wrong={wrong} no_answer={missing}")


main()
