struct A(Movable):
    var f0: B
    def __del__(deinit self):
        pass

struct B(Movable):
    var f0: A

def h():
    var b: Bool = 6
    print(b)
def main():
    print(1)
