def main():
    var x = UInt8(250)
    var steps = 0
    while x != 4:
        x += 1
        steps += 1
    print(steps, x)
