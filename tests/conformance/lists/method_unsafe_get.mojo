def first(xs: List[Int]) -> Int:
    return xs.unsafe_get(0)

def inc(mut x: Int):
    x += 1

def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs.unsafe_get(1), first(xs))
    var y = xs.unsafe_get(0)
    y = 9
    print(xs[0], y)
    ref r = xs.unsafe_get(1)
    r = 8
    print(xs[1])
    inc(xs.unsafe_get(2))
    print(xs[2])
    var ys: List[List[Int]] = [[1], [2, 3]]
    ref zs = ys.unsafe_get(1)
    print(len(ys.unsafe_get(1)), zs[1])
