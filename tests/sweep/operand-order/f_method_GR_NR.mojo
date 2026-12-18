def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    print("grow", len(xs))
    return 0


def show(a: Int, b: Int):
    print(a, b)


struct M(Movable):
    def __init__(out self):
        pass

    def two(self, a: Int, b: Int) -> Int:
        print(a, b)
        return a + b


def main():
    var n = 7
    var xs: List[Int] = [0]
    var m = M()
    print(m.two(grow(xs), n[xs[0]]))
    print(len(xs))
