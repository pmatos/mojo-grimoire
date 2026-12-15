struct C(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 5
    def __del__(deinit self):
        print("del C")

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[Int]:
        print("get")
        return [1]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.v = 1

def f() -> List[List[Int]]:
    var q = Q()
    var c = C()
    return [q[0], [c.v]]

def main():
    print(f())
