struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Copyable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^


def nested(inner_break: Bool, outer_break: Bool):
    var w = W(C(10), C(20))
    var i = 0
    while i < 2:
        i += 1
        var j = 0
        while j < 2:
            j += 1
            var k = C(i * 10 + j)
            if j == 1:
                print("first", k.id)
                if inner_break:
                    break
                continue
            print("later", k.id)
            w.a = C(i + j)
        ref a = w.a
        if i == 1:
            print("outer", a.id)
            if outer_break:
                break
            continue
        print("last", w.b.id)
    print("done", w.a.id)


def main():
    nested(True, True)
    nested(True, False)
    nested(False, True)
    nested(False, False)
