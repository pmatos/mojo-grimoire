def same(ref x: Int) -> ref[x] Int:
    return x


def replace(mut x: Int, v: Int):
    x = v


def main() raises:
    var r = range(16)
    r.curr = 2
    r.curr += next(r)
    print(r.curr, r[0])

    var s = range(2, 8)
    ref p = same(s.start)
    p += s.__next__()
    print(p, s[0])
    print(p, next(s), s.start)

    replace(r.end[0], s.start + 2)
    ref c = same(r.curr)
    c = r[1] + 4
    print(List[Int](r), List[Int](s))
