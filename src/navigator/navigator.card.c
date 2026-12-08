/* navigator.card.c: the navigators on the card (navigator.h), a navigator to a lane. The steps are navigator.h's own, the ones the
 * processor runs; a lane touches only its navigator's depth, walk and landing, its own row of landings, its own read's key and
 * junction, so no two lanes of a launch touch one word (but the refusal, which any lane may set and none clears) and the result is
 * the same in any order. The post and the entry are one lane each. */
#include "card/kernel.h"
#include "navigator/navigator.h"

KERNEL nav_posts(NavPost p) { nav_post_lane(&p, thread_index()); }

KERNEL nav_resolves(NavResolve r) { nav_resolve_lane(&r, thread_index()); }

KERNEL nav_arrives(NavArrive a) {
    u32 v = thread_index();
    if (v < a.lanes) nav_arrive_lane(&a, v);
}

KERNEL nav_enters(NavEnter e) { nav_enter_lane(&e, thread_index()); }

KERNEL nav_judges(NavJudge j) {
    u32 v = thread_index();
    if (v < j.lanes) nav_judge_lane(&j, v);
}

#ifndef __NVPTX__
CARD_RUN(nav_posts, NavPost)
CARD_RUN(nav_resolves, NavResolve)
CARD_RUN(nav_arrives, NavArrive)
CARD_RUN(nav_enters, NavEnter)
CARD_RUN(nav_judges, NavJudge)
const CardLane navigator_lanes[] = {{"nav_posts", nav_posts_lane},     {"nav_resolves", nav_resolves_lane},
                                    {"nav_arrives", nav_arrives_lane}, {"nav_enters", nav_enters_lane},
                                    {"nav_judges", nav_judges_lane},   {NULL, NULL}};
#endif
