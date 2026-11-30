#!/bin/bash
# run_mx_read.sh STATE TAG: heard:2:0 on sets_rows.tsv and marks_rows.tsv for one state (a host ruler), then the tables by place and set
S=${S:?}; U=${U:?}; B=${B:?}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; export LD_LIBRARY_PATH=$S/nocard2; cd $S/reach; sha=$(sha256sum $ST | cut -d' ' -f1); t0=$(date +%s)
for rows in sets_rows marks_rows; do rsha=$(sha256sum $rows.tsv | cut -d' ' -f1); out=mx_${TAG}_${rows}; rm -rf $out
  $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 $rows.tsv $rsha $ST $sha $out heard:2:0 > log_mx_${TAG}_${rows}.txt 2>&1 & done; wait
blk=$(grep -c '^heard ' $ST); arg=$([ "$blk" = 1 ] && echo $ST || echo -)
{ echo "## $TAG (state sha ${sha:0:8}; reads $(( $(date +%s) - t0 )) s; $(date -u +%H:%M:%SZ)); the split is $([ "$blk" = 1 ] && echo "the block's own" || echo "one half at every place (no block in the state: what a founding would meet)")"; for rows in sets_rows marks_rows; do python3 push_by_set.py $rows.tsv mx_${TAG}_${rows}/heard.tsv $arg; done; } > mx_${TAG}.txt; grep -E "^##|answer: item|answer: end|prompt: item|summed" mx_${TAG}.txt
