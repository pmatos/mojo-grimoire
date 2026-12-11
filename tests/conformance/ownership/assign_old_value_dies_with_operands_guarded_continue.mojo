def never_taken() -> Bool:
    return False


struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def __add__(self, o: T) -> T:
        print("add", self.n, o.n)
        return T(self.n + o.n)


def first(a: T, b: T) -> T:
    print("first", a.n, b.n)
    return a


def first3(a: T, b: T, c: T) -> T:
    print("first3", a.n, b.n, c.n)
    return a


def mk(k: Int) -> T:
    print("mk", k)
    return T(k)


def pickc(ref a: T, ref b: T, c: T, f: Bool) -> ref [a, b] T:
    print("pickc", a.n, b.n, c.n)
    if f:
        return a
    return b


def take2(var x: T, y: T) -> T:
    print("take2", x.n, y.n)
    return T(x.n + y.n + 1000)


def later_declared():
    var a = T(1)
    var b = T(5)
    a = first(a, b)
    print("a", a.n)


def earlier_declared():
    var b = T(5)
    var a = T(1)
    a = first(a, b)
    print("a", a.n)


def among_three():
    var c = T(6)
    var a = T(1)
    var b = T(5)
    a = first3(c, a, b)
    print("a", a.n)


def with_temporary():
    var b = T(5)
    var a = T(1)
    a = first3(a, mk(7), b)
    print("a", a.n)


def operator():
    var a = T(1)
    var b = T(5)
    a = b + a
    print("a", a.n)


def new_value_unused():
    var b = T(5)
    var a = T(1)
    a = a + b
    print("unused")


def old_value_unread():
    var b = T(5)
    var c = T(6)
    var a = T(1)
    print("a", a.n)
    a = b + c
    print("unread")


def copied_to_var_param():
    var b = T(5)
    var a = T(1)
    a = take2(a, b)
    print("copied")


def returned_reference():
    var a = T(1)
    var b = T(5)
    var c = T(6)
    a = pickc(a, b, c, False)
    print("a", a.n)


def read_in_index_only():
    var l = [T(10), T(20)]
    var a = T(0)
    a = l[a.n]
    print("index only")


def in_loop():
    var a = T(1)
    var i = 0
    while i < 2:
        if never_taken(): continue
        var b = T(5 + i)
        a = first(a, b)
        i += 1
    print("a", a.n)


def in_branch(k: Int):
    var a = T(1)
    var b = T(5)
    if k > 0:
        a = first(b, a)
    print("a", a.n)


def var_param(var y: T):
    var b = T(5)
    var c = T(6)
    y = first3(c, y, b)
    print("var_param")


def main():
    later_declared()
    print("--")
    earlier_declared()
    print("--")
    among_three()
    print("--")
    with_temporary()
    print("--")
    operator()
    print("--")
    new_value_unused()
    print("--")
    old_value_unread()
    print("--")
    copied_to_var_param()
    print("--")
    returned_reference()
    print("--")
    read_in_index_only()
    print("--")
    in_loop()
    print("--")
    in_branch(1)
    print("--")
    var_param(T(1))
