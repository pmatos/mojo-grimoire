@fieldwise_init
struct Tracked(Copyable, Movable):
    var n: Int

    def __del__(deinit self):
        print("del", self.n)


@fieldwise_init
struct Holder(Movable):
    var ts: List[Tracked]


def main():
    var h = Holder([Tracked(1), Tracked(2)])
    ref r = h^.ts[0]
    r = Tracked(9)
    print(h.ts[0].n)
