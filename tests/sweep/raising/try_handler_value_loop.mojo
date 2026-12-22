struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def use(t: T):
    print("use", t.n)


def check(b: Bool) raises:
    print("check", b)
    if b:
        raise Error("boom")


def loop(b: Bool):
    var x = T(1)
    try:
        check(b)
        for _ in range(2):
            print("in loop")
    except:
        use(x)
    print("after loop")


def plain(b: Bool):
    var x = T(2)
    try:
        check(b)
        print("in body")
    except:
        use(x)
    print("after plain")


def branch(b: Bool):
    var x = T(3)
    try:
        check(b)
        if not b:
            print("in branch")
    except:
        use(x)
    print("after branch")


def main():
    loop(False)
    plain(False)
    branch(False)
