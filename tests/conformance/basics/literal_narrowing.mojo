@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int


def take(x: Int) -> Int:
    return x


def main():
    var a = 4611686018427387904 * 4
    print(a)
    print(take(4611686018427387904 * 4 + 1))
    print([4611686018427387904 * 4, 4611686018427387904 * 4 + 1])
    var st = S(4611686018427387904 * 4)
    print(st.n)
    print(-9223372036854775809)
    var xs = [10, 20]
    print(xs[4611686018427387904 * 4 + 1])
    print(xs[0 - (4611686018427387904 * 4)])
    print(len(List[Int](range(4611686018427387904 * 4 + 3))))
    var z = 0
    print((4611686018427387904 * 4) == z)
    print((4611686018427387904 * 4) > z)
    print(4611686018427387904 * 4 + z)
