/* Exact slow-coloring excesses on K(r,s), with one full row emitted.
   Build with cc -O3 -std=c99 profile.c -o profile
   Run ./profile > profile.csv
   The computed rectangle has r <= 6400, s <= 25600. In particular
   F(r,s) <= r+s <= 32000, so unsigned short suffices. */
#ifdef HEADERLESS_CRT
/* For the Windows Lean toolchain with no system headers installed. */
int printf(const char *, ...);
#else
#include <stdio.h>
#endif

enum { R = 6400, S = 4*R };
static unsigned short f[R + 1][S + 1];

/* Is the value at least k?  At a given a, the first inequality requires
       b >= max(1, k - F(r-a,s)).
   This minimum is nondecreasing in a.  Choosing it also makes the second
   inequality as easy as possible.  When that inequality fails, EVERY
   subsequent a below k - F(r,s-b) fails.  This allows a jump. */
static int reachable(int r, int s, int k)
{
    int a = 1;
    while (a <= r) {
        int b = k - f[r - a][s];
        if (b < 1) b = 1;
        if (b > s) return 0;
        int need = k - f[r][s - b];
        if (need <= a) return 1;
        a = need;
    }
    return 0;
}

int main(void)
{
    for (int r = 1; r <= R; ++r) {
        for (int s = r; s <= S; ++s) {
            int z = f[r - 1][s];
            if (z < f[r][s - 1]) z = f[r][s - 1];
            while (reachable(r, s, z + 1)) ++z;
            f[r][s] = (unsigned short)z;
            if (s <= R) f[s][r] = f[r][s];
        }
    }
    printf("r,s,excess\n");
    for (int s = R; s <= S; ++s)
        printf("%d,%d,%d\n", R, s, (int)f[R][s]);
    return 0;
}
