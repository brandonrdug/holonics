#!/bin/bash
# run_plant.sh STATE TAG [ROWS] [TICK:HEAD]: read-reach's heard setting on the planted lines at a saved state (a host ruler, about 10 s)
S=${S:?}; U=${U:?}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; rows=${3:-plant_rows.tsv}; TH=${4:-3:0}; B=${B:?}; export LD_LIBRARY_PATH=$S/nocard2
cd $S/reach; sha=$(sha256sum $ST | cut -d' ' -f1); rsha=$(sha256sum $rows | cut -d' ' -f1); out=out_pl_$TAG; rm -rf $out
$B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 $rows $rsha $ST $sha $out heard:$TH 2>&1 | tail -1
