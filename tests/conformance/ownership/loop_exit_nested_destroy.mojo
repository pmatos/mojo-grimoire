struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def take(var d: D):
    print("take", d.n)

def main():
    var x = D(1)
    var i = 0
    while i < 3:
        i += 1
        var j = 0
        while j < 3:
            j += 1
            if j == 2:
                break
            print("inner", i, j, x.n)
        if i == 2:
            break
    print("after", i)
