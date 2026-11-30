#!/bin/bash
# run_hr2.sh STATE TAG [ROWS]: a state read on the host at the last tick, head 0 (read-reach heard:3:0): the tables of heard_forms.py, heard_where.py and heard_places.py
S=${S:?the folder holding reach/ and the stand-in driver library}; U=${U:?the folder holding the staged inputs}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; rows=${3:-forced_rows.tsv}; B=${B:?the athena binary}; export LD_LIBRARY_PATH=$S/nocard2
cd $S/reach; sha=$(sha256sum $ST | cut -d' ' -f1); rsha=$(sha256sum $rows | cut -d' ' -f1); out=out_hr_$TAG; rm -rf $out
$B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 $rows $rsha $ST $sha $out heard:3:0 2>&1 | tail -1
python3 heard_forms.py $rows $out/heard.tsv 0 > hr_${TAG}.txt
python3 heard_where.py $rows $out/heard.tsv > hr_where_${TAG}.txt
python3 heard_places.py $rows $out/heard.tsv > hr_places_${TAG}.txt
date -u
