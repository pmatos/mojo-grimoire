def bad(n: Int) raises -> Int:
    print("bad", n)
    if n > 0:
        raise Error("no")
    return n


def main():
    var xs: List[Int] = [1, 2, 3]
    try:
        print(xs[bad(0):bad(1)])
    except e:
        print("caught", xs)
