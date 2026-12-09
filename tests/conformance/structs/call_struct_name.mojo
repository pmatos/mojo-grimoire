struct M(Movable):
    var f: Bool
    def __init__(out self, f: Bool):
        self.f = f
    def same(self) -> Bool:
        return self.f
    def peek(imm self) -> Bool:
        return self.f
    def get(ref self) -> Bool:
        return self.f

def main():
    var m = M(True)
    print(M.same(m))
    print(M.peek(m))
    print(M.get(m))
    print(M.same(m))
