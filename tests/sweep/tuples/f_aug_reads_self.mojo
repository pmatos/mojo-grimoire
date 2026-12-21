def g(mut t: Tuple[Int, Int]) -> Int:
    t[0] = 100
    return 1


def main():
    var t = (1, 2)
    t[0] += g(t)
    print(t)
