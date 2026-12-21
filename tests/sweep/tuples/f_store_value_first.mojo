def g(mut t: Tuple[Int, Int]) -> Int:
    t[1] = 100
    return 5


def main():
    var t = (1, 2)
    t[0] = g(t)
    print(t)
