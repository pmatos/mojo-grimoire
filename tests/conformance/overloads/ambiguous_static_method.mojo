@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

    def m(self, k: List[Int]) -> Int:
        return 1

    def m(self, k: Array[Int, 2]) -> Int:
        return 2
def main():
    var s = S(1)
    print(S.m(s, [1, 2]))
