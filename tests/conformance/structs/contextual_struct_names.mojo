@fieldwise_init
struct mut(Movable):
    var out: Int


@fieldwise_init
struct out(Movable):
    var deinit: Int


@fieldwise_init
struct deinit(Movable):
    var raises: Int


@fieldwise_init
struct raises(Movable):
    var mut: Int


def main():
    var a: mut = mut(1)
    var b: out = out(2)
    var c: deinit = deinit(3)
    var d: raises = raises(4)
    d.mut += a.out
    print(a.out, b.deinit, c.raises, d.mut)
