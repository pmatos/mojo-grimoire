def never_taken() -> Bool:
    return False


@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int
    def __deinit__(deinit self):
        print("del", self.id)

def main():
    var v = S(2)
    print("mid")
    if True:
        ref r = v
    var i = 0
    while i < 2:
        if never_taken(): continue
        ref s = v
        i += 1
    print("end")
