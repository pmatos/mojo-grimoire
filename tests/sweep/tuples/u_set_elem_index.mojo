def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var xs: List[Int] = [1, 2, 3]
    var i = 0
    xs[i], i = (7, 2)
    print(xs, i)
