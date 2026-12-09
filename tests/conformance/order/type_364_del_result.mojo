struct A(Movable):
    var x: Int

    def __del__(deinit self) -> Int:
        return 3

def main():
    print(1)
