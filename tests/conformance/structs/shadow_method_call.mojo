@fieldwise_init
struct S(Copyable):
    var v: Int

    def bump(mut self):
        self.v += 1


def main():
    var s = S(1)
    if True:
        var s = S(10)
        s.bump()
        print("in", s.v)
    s.bump()
    print("out", s.v)
