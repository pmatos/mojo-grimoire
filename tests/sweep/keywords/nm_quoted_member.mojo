@fieldwise_init
struct S:
    var `if`: Int
    var `guard`: Int

    def `while`(self) -> Int:
        return self.`if`

    def `none`(self) -> Int:
        return self.guard


def main():
    var s = S(1, 2)
    s.if += 10
    s.`guard` += 10
    print(s.while(), s.`while`(), s.none(), s.`none`())
