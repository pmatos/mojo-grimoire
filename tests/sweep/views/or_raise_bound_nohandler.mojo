def bad(n: Int) raises -> Int:
    print("bad", n)
    if n > 0:
        raise Error("no")
    return n


def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs[bad(0):])
