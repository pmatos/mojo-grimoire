struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del T", self.n)

def f(b: T) -> T:
    var r = T(7)
    return r

def main():
    var b = T(2)
    var r = f(b)
    print(r.n)
    print("end")
