@fieldwise_init
struct S2(ImplicitlyCopyable):
    var f0: Bool
    def __deinit__(deinit self: S2):
        print(0)

def main():
    var u0: S2
    u0 = S2(False)
    var v2: S2 = u0
    print()
    ref r3 = v2
