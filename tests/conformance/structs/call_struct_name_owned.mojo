struct O(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def take(var self) -> Int:
        return self.n + 1
    def __deinit__(deinit self):
        print(self.n)

def main():
    var o = O(4)
    print(O.take(o^))
