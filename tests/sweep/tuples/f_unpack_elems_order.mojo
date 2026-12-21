def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var xs: List[Int] = [1, 2]
    xs[num(0)], xs[num(1)] = (num(3), num(4))
    print(xs)
