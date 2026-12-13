@fieldwise_init
struct S(ImplicitlyCopyable):
    var x: Int

    def m(var self) -> ref [self] S:
        return self


def main():
    var x = S(1)
    ref r = x.m()
    print(x.x)
