def inc(mut n: Int):
    n += 1
    print("inc", n)


@fieldwise_init
struct U(Copyable):
    var n: Int
    var m: Int

    def go(mut self, c: Bool):
        inc(self.n if c else self.m)

    def ro(self, c: Bool) -> Int:
        return self.n if c else self.m


def main():
    var u = U(1, 2)
    u.go(True)
    u.go(False)
    print(u.n, u.m, u.ro(True))
