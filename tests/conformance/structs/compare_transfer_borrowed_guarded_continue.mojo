def never_taken() -> Bool:
    return False


@fieldwise_init
struct S(Movable):
    var n: Int

    def __lt__(self, other: S) -> Bool:
        print("lt", self.n, other.n)
        return self.n < other.n

    def __eq__(self, ref other: S) -> Bool:
        print("eq", self.n, other.n)
        return self.n == other.n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var p = S(1)
    print(p^ < S(2))
    print(S(0) < p^)
    var t = True
    while S(1) == p^ and t:
        if never_taken(): continue
        print("loop", p.n)
        t = False
    print("last")
    print(S(5) < p^)
    print("end")
