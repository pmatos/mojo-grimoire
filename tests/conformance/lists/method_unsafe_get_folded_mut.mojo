def inc(mut x: Int):
    x += 1


def main():
    var xs: List[Int] = [4, 5]
    inc(xs.unsafe_get(-1 + 1))
    print(xs[0], xs[1])
