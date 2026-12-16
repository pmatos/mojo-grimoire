def lookup(xs: List[Int], start: Int, stop: Int):
    try:
        print(start, stop, xs.index(2, start, stop))
    except e:
        print(start, stop, e)

def main() raises:
    var xs: List[Int] = [1, 2, 3, 2]
    print(xs.index(2), xs.index(2, 2), xs.index(2, 1, None))
    lookup(xs, 0, 1)
    lookup(xs, 1, 2)
    lookup(xs, 2, 3)
    lookup(xs, -1, 4)
    lookup(xs, -8, 8)
    lookup(xs, 0, -1)
    lookup(xs, 2, -1)
    lookup(xs, 4, 12)
    lookup(xs, 2, 1)
