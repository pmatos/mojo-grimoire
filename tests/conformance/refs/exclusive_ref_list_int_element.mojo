def inspect(ref xs: List[Int], value: Int):
    print(len(xs) + value)


def main():
    var xs: List[Int] = [1, 2]
    inspect(xs, xs[0])
