@fieldwise_init
struct C(Copyable):
    var n: UInt8

    def bump(mut self):
        self.n += 200


def main():
    var c = C(100)
    c.bump()
    print(c.n)
    c.bump()
    print(c.n)
