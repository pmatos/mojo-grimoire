struct A(ImplicitlyCopyable):
    var f0: Array[A, 2]
    def m2(self):
        var x = self
        print(1)
    def __del__(deinit self):
        pass

def main():
    print(1)
