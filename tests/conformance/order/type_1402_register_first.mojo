struct Envelope(RegisterPassable):
    var payload: Array[Payload, 2]

    def __deinit__(deinit self):
        pass

struct Payload(Movable):
    var n: Missing

def main():
    print(1)
