struct A(ImplicitlyCopyable):
    var f0: Array[A, 2]
    def copy(self) -> Self:
        return self
    def m(self):
        var b: Bool = 6
        print(b)
    def __del__(deinit self):
        pass

def main():
    print(1)
