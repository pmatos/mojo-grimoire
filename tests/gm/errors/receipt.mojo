def reserve(available: Int, wanted: Int) raises -> Int:
    if wanted > available:
        raise Error("out of stock")
    return available - wanted


def order(units: Int) -> Int:
    try:
        return reserve(8, units)
    except:
        return 8
    finally:
        print("requested", units)


def main():
    print("left", order(6))
    print("left", order(9))
