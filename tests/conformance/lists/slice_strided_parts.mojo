def nothing():
    print("nothing")


def part(n: Int) -> Int:
    print("part", n)
    return n


def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs[part(0):part(2):part(1)])
    print(xs[nothing():2:1])
    print(xs[::1 + 1], xs[-1 * 2::1], xs[::[1]], xs[[1] + 0::1])
    print(xs[0:xs.pop():1])
    print(xs)
