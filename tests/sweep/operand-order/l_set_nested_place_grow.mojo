struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("get", k)
        return k * 10

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def peek(k: Int) -> Int:
    print("peek", k)
    return k


def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    print("grow", len(xs))
    return 0


def one(a: List[Int], b: Int):
    print(a, b)


def nest(a: List[List[Int]], b: Int):
    print(a, b)

def main():
    var k = 1
    var r = R()
    var xs: List[Int] = [5]
    var l: List[List[Int]] = []
    print(len(l))
    l = [[xs[0]], [grow(xs)]]
    print(l)
    print("k", k, len(xs))
