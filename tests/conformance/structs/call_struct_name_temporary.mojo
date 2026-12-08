struct T(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def scaled(self, k: Int) -> Int:
        return self.n * k
    def __deinit__(deinit self):
        print(self.n)

def main():
    print(T.scaled(T(7), 3))
