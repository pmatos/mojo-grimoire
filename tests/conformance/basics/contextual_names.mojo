def mut(imm out: Int) raises -> Int:
    return out + 1


def out(out raises: Int):
    raises = 3


def deinit(mut mut: Int, var deinit: Int):
    deinit += 1
    mut += deinit


def raises(raises: Int) raises -> Int:
    return raises + 2


def borrow(ref deinit: Int) -> ref [deinit] Int:
    return deinit


def show():
    var mut = 1
    ref out = mut
    out += 2
    var deinit = 4
    var raises = 5
    print(mut, out, deinit, raises)


def main() raises:
    show()
    var n = mut(out())
    deinit(n, 5)
    print(borrow(n), raises(n))
