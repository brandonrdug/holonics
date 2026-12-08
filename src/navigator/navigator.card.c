/* navigator.card.c: the navigators on the card (navigator.h), a navigator to a lane. The steps are navigator.h's own, the ones the
 * processor runs; a lane touches only its navigator's depth, walk and landing and its own row of landings, so no two lanes of a
 * launch touch one word (but the refusal, which any lane may set and none clears) and the result is the same in any order. */
#include "card/kernel.h"
#include "navigator/navigator.h"

KERNEL nav_arrives(NavArrive a) {
    u32 v = thread_index();
    if (v < a.lanes) nav_arrive_lane(&a, v);
}

KERNEL nav_judges(NavJudge j) {
    u32 v = thread_index();
    if (v < j.lanes) nav_judge_lane(&j, v);
}

#ifndef __NVPTX__
CARD_RUN(nav_arrives, NavArrive)
CARD_RUN(nav_judges, NavJudge)
const CardLane navigator_lanes[] = {{"nav_arrives", nav_arrives_lane}, {"nav_judges", nav_judges_lane}, {NULL, NULL}};
#endif
