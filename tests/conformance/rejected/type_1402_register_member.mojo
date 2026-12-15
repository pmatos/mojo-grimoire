struct Envelope(RegisterPassable):
    var payload: Payload

struct Payload(Movable):
    var n: Int

def main():
    print(1)
