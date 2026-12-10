struct M:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def get(self) -> Int:
        return self.n
    def get(self, g: Bool) -> Int:
        return 0
def main():
    var m = M(7)
    print(M.get(m), M.get(m, True), m.get(), m.get(False))
