@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def check(w: W, i: Int) raises -> Bool:
    print("check", w.n, i)
    if i == 2:
        raise Error("c")
    return True


def main():
    try:
        var a = W(1)
        var i = 0
        while check(a, i):
            var b = W(i + 10)
            use(b)
            i += 1
    except:
        print("handler")
    print("end")
