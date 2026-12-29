/* Independent check by binary search on the score and by intervals of
   vertical marks. The main program instead grows from the adjacent values
   and jumps in the horizontal direction. This file is optional.
   cc -O3 -std=c99 check.c -o check
   ./check > second.csv */
#ifdef HEADERLESS_CRT
int printf(const char *, ...);
#else
#include <stdio.h>
#endif

enum { N = 6400, M = 4*N };
static unsigned short e[M+1][N+1];

static int feasible(int x, int y, int target) {
    int b = 1;
    while (b <= y) {
        int a = target - e[y-b][x];
        if (a > x) return 0;
        if (a <= 0) a = 1;
        int limit = target - e[y][x-a];
        if (b >= limit) return 1;
        b = limit;
    }
    return 0;
}

static int solve(int x, int y) {
    /* Start with a lower bound, double the excess over the lower bound
       until infeasible, then bisect. The bound F <= x+y is sufficient. */
    int lo = e[y][x-1];
    if (lo < e[y-1][x]) lo = e[y-1][x];
    int hi = lo+1;
    while (hi <= x+y && feasible(x,y,hi)) {
        hi += hi-lo;
    }
    while (hi > lo+1) {
        int k = lo+(hi-lo)/2;
        if (feasible(x,y,k)) lo = k;
        else hi = k;
    }
    return lo;
}

int main(void) {
    printf("r,s,excess\n");
    for (int y=1; y<=M; ++y) {
        int last = y < N ? y : N;
        for (int x=1; x<=last; ++x) {
            e[y][x] = (unsigned short)solve(x,y);
            if (y<=N) e[x][y] = e[y][x];
        }
        if (y>=N) printf("%d,%d,%d\n",N,y,(int)e[y][N]);
    }
    return 0;
}
